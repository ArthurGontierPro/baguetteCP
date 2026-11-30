# Interval literals as the only events: a design study (D-0282)

2026-11-30, agent-interval, branch `wave127-interval`. No solver code changed. The instrument
is `bench/interval/` (generator, runner, README), the decision record D-0282.

## 1. The idea, on one example

Take `x in 0..15`. Today baguette names its events `x_ge_1 .. x_ge_15` (order encoding, 15
variables and 14 ladder clauses in the `.opb`), or, on the bits arm, `x_bit_0 .. x_bit_3`
with `x_ge_v` minted in the proof on demand. The proposal relayed from Ciaran McCreesh: one
family `x_{a:b}` meaning `a <= x <= b`. Then `x >= 7` is `x_{7:15}`, `x = 5` is `x_{5:5}`,
`x != 5` is `~x_{5:5}`, and a hole `x not in 5..12` is the single literal `~x_{5:12}`. A wide
domain becomes a tree: `x_{0:15}` has children `x_{0:7}` and `x_{8:15}`, and so on, and a
proof only names the nodes it touches. The question is whether the consistency between a node
and its children, and between overlapping intervals, goes through as `rup`, and what it would
cost baguette.

## 2. What GCS has

Clone of `github.com/ciaranm/glasgow-constraint-solver` at `/scratch/arthur/gcs-interval-study`,
main `20c46472` (2026-11-27). The idea is not on a side branch: **it is on GCS main**, built
June to September 2026.

| where | what |
|---|---|
| main `20c46472`, `dev_docs/range_literals_spec.md`, `dev_docs/literal-encodings.tex` (a revision of §3.2 to §3.3 of Matthew McIlree's thesis, with proofs), `gcs/innards/proofs/names_and_ids_tracker.cc` (`need_invar`, `need_gevar`) | **range ("in") literals**, implemented. Three atom kinds over the BITS encoding: `gevar` `x>=v` reified on the bit sum by `red`, `eqvar` `x=v <=> x>=v & ~x>=v+1`, `invar` `[x in a..b] <=> x>=a & ~x>=b+1`. Lazy, all at proof level Top. Kept consistent by four invariants: `Inv-Chain` (each new order atom linked to its neighbours by a `rup` clause), `Inv-Part` (a partition of the declared range into CELLS that only refines; every literal is a union of adjacent cells; every cell has a literal), `Inv-Cover` (split coverings `~G or C1 or .. or Ck`, overhang coverings, one root covering), `Inv-Cont` (an edge `~E or E'` between immediately nested literals). Witness suite W1 to W9 (`range_witness_w*_test.cc`), every one veripb-checked. Measured cost: proof lines flat in w, 68 lines for a bare variable at w = 10^3 to 10^6 (literal-encodings.tex, "Cost"). |
| branch `opb-interval-atoms`, `6e3cf0ed` (2026-11-02), 1 commit ahead | range literals defined IN THE `.opb` while the model is written (`In`'s at-least-one row names one literal per maximal run of allowed values). Changes the `.opb` cake_pb_cp must reproduce (`scp_chain_in_const_sat` fails until cake follows). Unmerged. |
| branch `range-literals`, `af3e99fb` (2026-06-11), 11 ahead | PR #281, the archived first implementation; its refuted designs are Appendix C of literal-encodings.tex. |
| branch `range-literal-proof-logging-doc`, `1a49db03` (2026-06-02) | the design note `dev_docs/range-literal-proof-logging.md`: why a half-reified range literal is inert, the forward link `r or x!=v`, the reverse covering, the containment chain. |
| branch `range-interval-nogoods`, `085fa956` (2026-06-17), 39 ahead | interval branching (`reject_random_interval`) with restarts and nogoods. |

What GCS does NOT do: replace the bits. Every GCS atom, including the interval ones, is defined
over a variable's bit vector, and the linear rows of the `.opb` are over bits. The "tree" of
GCS is the partition refined lazily by the requests (each split adds a node and its children),
not a fixed tree over the domain. GCS's baseline, which the idea competes with in baguette, is
therefore what baguette's bits arm already does for order atoms (PROOF-FORMAT section 3, "Bits
encoding": the same `red` pair), plus equality and interval atoms, which baguette's bits arm
refuses today (`Encoding.ensure_direct` refuses a bits variable; a variable with declared holes
or held by element, table, all_different, gcc or cumulative stays on the ladder, D-0130 §3.4).

## 3. Why a tree cannot be the base of the `.opb`

The model rows must name `x` as a 0/1 sum. `x + y <= c` over the ladder is `sum x_ge_v + sum
y_ge_v <= c` (w terms a variable), over bits `sum 2^i x_bit_i + ...` (log2 w terms). A tree
grown on demand has, at any moment, cells wider than one value, and no 0/1 combination of cell
literals equals `x`. So the base must be complete at declaration, and the candidates are:

| base | variables per integer | the node `[8, 11]` of `x in 0..15` is |
|---|---|---|
| order ladder | w − 1 | `x_ge_8 & ~x_ge_12` (two existing literals) |
| bits | log2 w | the cube `x_bit_3 & ~x_bit_2`: **the bits ARE the complete binary tree of dyadic intervals**, each node the cube of its top bits |
| radix-k digits, `x = 4 d1 + d0`, each digit on its own ladder | (k − 1) log_k w | `d1 = 2`, i.e. `d1_ge_2 & ~d1_ge_3`: Ciaran's "tree of small domains" read literally, a k-ary tree whose levels are small domains |

Radix k interpolates between bits (k = 2) and the ladder (k = w). It does not escape D-0127:
a bound `x >= v` that is not a multiple of k^L is a lexicographic comparison over the digits,
and a linear row over digits is a big-coefficient row, across which a bound does not travel by
unit propagation any more than across bits (section 5, row `lin_rup`). So the interval literals
are a PROOF-SIDE layer over a complete base, and the base for wide domains is bits. That is
GCS's design, and it is the one measured here.

## 4. The encoding

### 4.1 E1 (recommended): an interval layer over the bits arm, GCS's invariants

Example, `x in 0..15` on bits (`x_bit_0..3`, two bound rows in the `.opb`, no ladder).

- **Order atoms are intervals with the top end at hi.** `x >= v` is `x_ge_v`, read as
  `[x in v..hi]`, minted by baguette's existing `red` pair (PROOF-FORMAT section 3), names
  unchanged. The ladder survives as the right spine of the tree, but only over touched values:
  each new atom is joined to its minted neighbours `u < v < t` by `rup ~x_ge_v x_ge_u` and
  `rup ~x_ge_t x_ge_v` (GCS's `Inv-Chain`; baguette writes these two today as `pol` + `ia`).
- **Interval and equality atoms**: `x_in_a_b` (a < b) and `x_eq_v` (= `[v, v]`, the name the
  direct encoding already uses), each a `red` pair over its two cuts:

  ```
  red +2 ~x_in_5_12 +1 x_ge_5 +1 ~x_ge_13 >= 2 : x_in_5_12 -> 0 ;    x_in -> both cuts
  red +1 x_in_5_12 +1 ~x_ge_5 +1 x_ge_13 >= 1 : x_in_5_12 -> 1 ;     both cuts -> x_in
  ```

  A cut at a declared bound is a constant and is left out (`[0, 7]` has one cut).
- **The partition** (GCS's `Inv-Part`, `Inv-Cover`, `Inv-Cont`): requesting `[5, 12]` splits
  the cell it falls in at 5 and 13 (at most two splits, at most four new cell literals), writes
  one binary split covering per split (`rup ~G G1 G2`), one covering of the request by its cells,
  and a containment edge `rup ~E E'` to each immediate neighbour in the nesting order.
- **Events.** A bound change is a unit on `x_ge_v`. `x = v` is `x_eq_v`. A hole `x != v` is
  `~x_eq_v`. A gap `x not in a..b` is `~x_in_a_b`, or, with no new name, the clause
  `~x_ge_a or x_ge_(b+1)` that D-0269 already writes for a bulk gap.
- **Reasons and learned clauses** are clauses over all three kinds. The gain over order
  literals alone: a reason "x not in 5..12" is ONE literal `x_in_5_12` in a clause, where with
  order literals it is a conjunction (`x_ge_5 & ~x_ge_13` false), which a single clause cannot
  hold and which learning today weakens to whichever bound was current.

Counts, per integer variable of width w with t touched values and r requested intervals:

| | order (today, ladder) | bits (today) | E1 |
|---|---|---|---|
| `.opb` variables | w − 1 | log2 w | log2 w |
| `.opb` rows of the encoding | w − 2 ladder + rows of width w | 2 bound rows, rows of width log2 w | 2, the same |
| proof lines to mint | 0 | ≤ 2 `red` + 2 links (`pol` + `ia` + `del` each) per atom | ≤ 2 `red` + 2 `rup` per atom; per interval ≤ 2 atoms + ≤ 4 cells × 2 `red` + ≤ 2 coverings + 1 request covering + containment edges, a constant |
| total | Θ(w) | Θ(log w + t) | Θ(log w + t + r), nothing proportional to w |

### 4.2 E2 (measured, not recommended): a balanced tree materialised on the path

A fixed dyadic (or k-ary) tree over the declared range, a node minted with its siblings when a
value under it is touched. Per touched value, log_k w levels of k literals, so 2 log2 w = 40
literals at w = 2^20 against E1's at most 4. Its only advantage is a partition that does not
depend on the order of the requests; the names are canonical in E1 already (`x_in_a_b` is fixed
by a and b). Section 5 measures its UP behaviour (`tree_*`) because it is the literal reading of
"a tree of small domains".

## 5. Evidence: VeriPB 3.0.2 on hand-written proofs

VeriPB 3.0.2 (`~/.cargo/bin/veripb`, source `d5644ca4`), fataepyc-06, one checker at a time
under `ulimit -v 16 GiB`. Toy family (`bench/interval/README.md`): `x = [a-1, b+1][ix]` (so
`x` has the wide gap `[a, b]`, a = w/4+1, b = 3w/4), the same for `y`, free variables for the
linear and structure tests, a satisfiable model and an unsatisfiable one; w = 16, 1024, 65536,
2^20. 369 checks, `bench/interval/results-2026-11-30.tsv`.

### 5.1 Every line is real

Every `ok` proof the design says should verify verified at all four widths (41 of them), and
**all 188 mutations were refused**: 176 with *"not implied by reverse unit propagation"* at the
mutated line, 12 (the `pol` arm's flipped `ia`) with *"not syntactically implied"*. The
mutations are a flipped literal, an off-by-one past the gap (`[a, b+1]` while b+1 is a value),
a value of `x` claimed removed, a containment edge whose inner interval sticks out, a covering
with a gap, a tree path closed on the sibling node. The satisfiable model leaves every claimed
literal open, so no `rup` was judged over a contradictory database (CLAUDE.md, D-0053, D-0066).

### 5.2 Which propagations are ONE `rup`

| propagation | order arm (ladder, clause rows) | interval arm (bits + E1) |
|---|---|---|
| gap `x not in [a, b]` implied by the element | 1 `rup` | **not 1 `rup`** (`direct`, refused at every w): the element's big-M rows do not reach the gap while `ix` is open. 3 `rup`: `~ix or ~R`, `ix or ~R`, `~R`, one per index value and the union |
| `x != v`, v inside the gap, as `~x_eq_v` | 1 `rup` | 1 `rup`: an equality atom fixes every bit, so the selector rows evaluate |
| bound across `vv + ss <= cz` (cz, k odd fractions of w) | 1 `rup` | **refused** at every w (D-0127 again); `pol` + `ia` verifies |
| the same over `zz + uu <= w-1` (aligned) | 1 `rup` | 1 `rup` **verifies** at every w: unit propagation fixes the bits one by one when the sum is all ones. A coincidence of the constants, the trap GCS's design note warns about, and the reason section 5.1 used unaligned constants for the claim |
| under `x >= a`: the gap lifts `x` to b+1, the row caps `y` | 1 `rup` | the gap (3 `rup`), then 1 `rup`; the `pol` is NOT needed (`nopol` verifies): once `x` is fixed by its element, the row is a bound on `y` alone |
| containment `~R' or R` between two nested intervals | n/a | 1 `rup` **with** chain links between the four cuts; **refused without** (`cont none`): two order atoms over bits do not imply each other by unit propagation unless one fixes the value |
| split covering `~R or R1 or R2` | n/a | 1 `rup`, with or without links: clause propagation through the shared cut |
| a dyadic path of log2 w nested nodes, `~leaf or top` | n/a | 1 `rup`, with or without the log2 w containment edges: the leaf is an equality atom, which fixes the bits |
| root refutation of the unsat model | 7 `rup` (a lone `rup >= 1` is refused: the elements need a split) | 16 mint + 4 links + 19 lines, 3 of them `pol`, 12 of them the element splits; naming the gaps as `x_in` (`ok`) or not (`nohole`) costs the same |

**Answer to the question asked.** Unit propagation sees through the interval layer itself:
binary split coverings (a k-way covering is the same walk through shared cuts, not measured), containment chains of depth log2 w, equality atoms against any
enclosing node, each ONE `rup`, constant in w. What it needs is the chain links between
neighbouring cuts (GCS's `Inv-Chain`); without them, nested intervals with wide cells do not
link. It does NOT see across the model rows over bits: a bound across a linear row is `pol`
(unless the constants are aligned), and a gap between two values a disjunctive row allows is one
`rup` per alternative. Both are properties of the bits base, not of the interval literals.

### 5.3 Size and time (the `ok` proof of the satisfiable model)

| w | order `.opb` | order `.pbp` | order veripb s / RSS | interval `.opb` | interval `.pbp` (hole / tree) | interval veripb s / RSS |
|---|---|---|---|---|---|---|
| 16 | 3.9 KB | 132 B | 0.00 / 9.5 MB | 1.5 KB | 0.7 / 1.6 KB | 0.00 / 11 MB |
| 1 024 | 287 KB | 137 B | 0.01 / 26 MB | 3.7 KB | 1.1 / 6.4 KB | 0.00 / 11 MB |
| 65 536 | 20.6 MB | 143 B | 0.42 / 356 MB | 6.3 KB | 1.5 / 14.5 KB | 0.00 / 11 MB |
| 2^20 | 351 MB | 146 B | 8.2 to 8.9 / 5.2 to 5.4 GB | 8.1 KB | 1.9 / 21.7 KB | 0.00 / 11 MB |

Lines of each interval proof, as mint / link / propagation, are the same at every width except
the tree: hole 6 / 1 / 3, eq 6 / 1 / 1, linear `pol` 4 / 0 / 2, jump 8 / 1 / 6, containment
12 / 5 / 1, covering 12 / 3 / 1, unsat 16 / 4 / 19. The dyadic tree costs 4 log2 w mint lines
and 1.8 log2 w links (80 / 36 at 2^20). The order arm's cost is entirely the `.opb` (six
variables of width w here): the proof stays one line and the checker's time is reading the
ladder, linear in w, as D-0127 found.

## 6. What it would cost baguette

### 6.1 What the interval layer gives that bits alone do not

| | bits today | bits + E1 |
|---|---|---|
| a declared hole, or one a propagator punches, on a wide variable | impossible: the variable is held on the ladder (D-0130 §3.4) | `~x_in_a_b` or `~x_eq_v`, a constant number of lines whatever w |
| families whose rows are one clause per value (element, table, all_different, gcc, member, regular, inverse) | held on the ladder | expressible: their reasons name `x_eq_v` / `x_in_a_b`; their `.opb` rows still have to be rewritten over bits, family by family |
| a gap in a reason or a learned clause | weakened to the current bound | one literal |
| a bound across a linear row over bits | `pol` + `ia` (D-0127) | the same: E1 changes nothing here |
| the `.opb` | unchanged | unchanged, if every interval literal stays in the `.pbp` |

So E1 is not a cheaper proof for what bits already do. It is what lets a bits variable carry
holes and per-value reasons at all, which today forces wide variables back onto the ladder.

### 6.2 Modules, and how deep

| module | change |
|---|---|
| `lib/proof/lit.ml` | one constructor `In of string * int * int` rendering `x_in_a_b`; `Eq` allowed on bits variables. The name is normative (PROOF-FORMAT §3): the user's decision |
| `lib/proof/encoding.ml` | the largest piece. `ensure_atom` exists; add `ensure_eq` for bits (lift `ensure_direct`'s refusal) and `ensure_in`, with a per-variable partition (sorted boundaries), the split / request coverings and the containment neighbours (an interval tree, as GCS's `containment_trees`). Chain links may stay `pol` + `ia` (both verify, section 5) |
| `lib/core/justify.ml`, `trace.ml` | a hole line on a bits variable cites `~x_eq_v` / `~x_in_a_b`; a hole implied by a row with a disjunction over bits (element's big-M rows) is one `rup` per support value, not one (section 5, `hole direct`) |
| `lib/core/domain.ml`, `store.ml` | none for the encoding: an interval literal is a proof-side name. The solver-side counterpart is D-0265's bulk gap (one trail entry per gap), which is independent |
| `lib/core/ladder.ml`, `order_reason.ml` | none: bounds stay order atoms; the bits arm of `ladder.ml` already handles a row with a bits term |
| `lib/core/learn.ml`, `learned.ml`, `analysis.ml` | the literal of the implication graph and of a learned clause gains two kinds. Today they are order literals, so this is the solver-side change with the widest reach, and it can wait: stage 1 can keep learning over bounds |
| propagators | per family: rows over bits, and reasons in eq / interval atoms. One M8-bits-encoding-T3-sized task per family (D-0265 (a)), element over a constant array and table first |
| `lib/proof/e2e.ml`, cake_pb_cp | none while interval literals stay in the `.pbp`. GCS's branch `opb-interval-atoms` puts them in the `.opb` and breaks cake's reproduction; E1 should not |
| lanes | the recorded proofs move only for models that put a variable on bits that the ladder holds today, so nothing moves while a switch is off |

### 6.3 A staged path, each stage behind a switch as `BAGUETTE_ALLDIFF_ROWS` is

1. `BAGUETTE_INTERVAL=off|wide`, default `off`. Under `wide`, a bits variable may carry
   `x_eq_v` and `x_in_a_b` (E1's minting and partition in `encoding.ml`, its unit tests with
   the mutations of `bench/interval/`, and GCS's witnesses W1 to W9 transcribed). No family
   uses it yet, so no artefact moves.
2. Element over a constant array on bits: rows `[i = j] -> x = A[j]` as big-M rows (one per
   index value, not one per value of x), the gap of the result as `~x_in_a_b`, justified by
   one `rup` per support plus one. This is the family D-0265 found punching 15 to 100 M values
   at the root; with the solver-side bulk gap it removes both the ladder and the per-value
   trail for it.
3. Table, then the direct-encoding families, each its own task and measurement.
4. Only then, and on a measured Challenge series, the question of a default. "Interval literals
   everywhere" (replacing the ladder for narrow domains too) is not on the path: on a narrow
   domain the ladder gives one-`rup` bounds across linear rows, which bits do not (section 5).

### 6.4 Estimated size

Stage 1: one agent, 400 to 700 lines in `encoding.ml` and `lit.ml` plus tests, and PROOF-FORMAT
§3 gains a subsection. Stage 2: one task of the size of M8-bits-encoding-T3 (D-0134). Each later
family: the same again. Learning over interval literals: a separate milestone, not needed for
stages 1 to 3.

## 7. Questions for Ciaran

What this study could not settle, and what a GCS branch or Ciaran's experience would tell.

1. **Is a tree ever better than the lazy partition?** GCS splits cells at the requested
   endpoints only. Was a fixed k-ary tree (or radix-k digits as the `.opb` base) tried and
   dropped, and why? Here it costs 2 log2 w literals per touched value against at most 4.
2. **The disjunctive model row.** A hole that an element's big-M rows imply is not one `rup`
   over bits while the index is open (section 5): it needs one `rup` per support. How does
   GCS's `Element` justify a wide gap of its result (the no-overlap walk of #900 / #929 gives
   71 lines flat in w; is that per support, per run, or both)?
3. **Bounds across linear rows.** Section 5 shows a bound crossing a bits row by `rup` when
   the constants are aligned (w a power of two, a sum of all ones) and failing otherwise. Does
   GCS write linear prunings over bits as `pol` everywhere, or does it try `rup` first?
4. **Theorem 3.3 in practice.** The witnesses W1 to W9 are the defence against a clause that
   every single `rup` check finds redundant but a later backtrack needs. Which of them bit in
   the solver rather than in a constructed test, and on what kind of instance?
5. **The `.opb` question.** `opb-interval-atoms` defines range literals in the `.opb` for `In`
   and breaks cake_pb_cp's reproduction. Is the plan for cake to learn range literals, or to
   keep them proof-only? baguette's `--e2e` depends on the same answer.
6. **Learning.** Does GCS's nogood learning (`range-interval-nogoods`) put range literals in
   learned clauses, and did it measure the effect on search, not only on proof size?
7. **Chain links as `rup` or `pol`.** GCS writes `Inv-Chain` as one `rup`; baguette writes
   the same clause as `pol` + `ia` + `del` (three lines). Both verify here at every width. Is
   there a checker-time reason (elaboration, cake_pb) to prefer one?
