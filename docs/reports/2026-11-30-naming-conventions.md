# Names and bits: baguette against GCS and cake_pb_cp (D-0289)

2026-11-30, agent-interval, branch `wave134-names`. A study. Nothing under `lib/`, `bin/`, `test/`
changed, and neither SPEC nor PROOF-FORMAT. Solver binary used for the examples: main `7a67d638`,
`_build/default/bin/main.exe` md5 `68089ccf204db7bf09a5209e22daf09b`. Checker: VeriPB 3.0.2
(`d5644ca4`). Instruments: `bench/interval/names/`.

## 1. The example the user found unreadable

`bench/interval/names/example.fzn`: `x in 1000..1007`, `y in 1000..1003`, `x + y <= 2005`, `x >= 1005`.
What baguette writes today, on its default configuration (bits):

```
* baguette: example.fzn
@c1 +1 x_bit_0 +2 x_bit_1 +4 x_bit_2 >= 0 ;                            x >= 1000
@c2 -1 x_bit_0 -2 x_bit_1 -4 x_bit_2 >= -7 ;                           x <= 1007
@c3 +1 y_bit_0 +2 y_bit_1 >= 0 ;
@c4 -1 y_bit_0 -2 y_bit_1 >= -3 ;
@c5 +1 ~x_bit_0 +2 ~x_bit_1 +4 ~x_bit_2 +1 ~y_bit_0 +2 ~y_bit_1 >= 5 ;  x + y <= 2005
@c6 +1 x_bit_0 +2 x_bit_1 +4 x_bit_2 >= 5 ;                            x >= 1005
```

(the right-hand column is added here; nothing in the file says it). Two separate things make it
unreadable. **The offset**: `x_bit_i` are the bits of `x - 1000`, so 1000 appears nowhere and
`x >= 1005` reads `>= 5`. **The normalisation**: a `<=` row is written with negated literals, so even
without the offset `x + y <= 2005` would read `>= 41` (section 4, C). The order encoding
(`--bits-above none`) has the same offset fold: its row `@c10` reads `+1 x_ge_1001 ... +1 x_ge_1007 >= 5`.

## 2. The facts, checked

| claim | verdict | where |
|---|---|---|
| the default is bits for every eligible variable since D-0201, `--bits-above none` is the order encoding | **true** | `encoding.ml:875` `bits_above = ref (Some 0)`; D-0201 |
| baguette's bits are of `x - lo`, unsigned | **true** | D-0130 (`DECISIONS.md:10855`), PROOF-FORMAT §3 "Bits encoding", the run above |
| GCS writes `x[ge5]`, `x[eq5]`, `x[in1_3]`, `x[b3]`, `x[sign]` | **false as written**: the prefix is `i[x]`, so GCS writes `i[x][ge5]`, `i[x][eq5]`, `i[x][in1_3]`, `i[x][b3]`, `i[x][sign]`, the SAME spelling as cake_pb_cp (`pb_base_of`, `names_and_ids_tracker.cc:1337`: `i[{name}]` for a model variable, `p[{index}_{name}]` for a proof-only one, `w[X][c]` for a view). A negative value is written `-3` ("matching cake", line 2647) | GCS main `20c46472` |
| cake writes `i[x][ge5]`, `i[x][b<j>]`, `i[x][sign]` | **true**; the sign bit exists only when `lo < 0`, and `h` is the bit length of `hi` (of `max(-lo-1, hi)` when `lo < 0`) | PROOF-FORMAT §3b, `e2e.ml` |
| GCS's bits are the two's complement of x | **true**, with cake's width rule; its sign bit is allocated only when the low bound is negative (`proof_model.cc`, `negative_bit_coeff`) | GCS main |
| `--e2e` bridges offset bits to cake's by an adder | **true**: a ripple-carry adder, one `red` pair per carry and per digit, then `pol` sums (`@BK`, `@BP`, `@BN`, `@BE1/2`, `@BL/@BU`) | PROOF-FORMAT §3b, T7 (D-0196) |

## 3. What VeriPB 3.0.2 accepts in a name, and what FlatZinc needs

Measured (`charset.py`, each name in an `.opb` row and minted by `red` in a `.pbp`,
`charset-2026-11-30.tsv`):

| accepted | refused (*"Unexpected token"*) |
|---|---|
| `x_ge_5`, `x_ge_m3`, `i[x][ge5]`, `i[x][ge-3]`, `i[x][in-3_-1]`, `i[x][sign]`, `p[3_x][b0]`, `x[ge5]`, `x-1`, `_x`, `X_INTRODUCED_12_`, `i[X_INTRODUCED_12_][ge5]` | `x.y`, `x$1`, `x:1`, `x@1`, `x~1`, `x#1`, `x'1`, `1x`, `[x]` |

So brackets and `-` are legal after a leading letter or `_`, and the bracket form needs no `m` for
negatives. baguette and cake sanitise a FlatZinc identifier the same way (every character outside
`[A-Za-z0-9_]` becomes `_`: `Lit.sanitize`, `fzn2scp.py`), so the `X` inside `i[X][..]` would be the
same string. On the Challenge set flattened for series-20261128 (1 575 instances, 29.7 M integer
declarations) **no declared identifier needs sanitising** (`lo_scan-series-20261128.tsv`, column `odd`).

**Which spelling to match.** GCS's and cake's are ONE spelling for a model variable, `i[X][ge5]`, so
the question "GCS or cake" does not arise. Two cautions:

- **A name must mean the same thing.** `i[x][b0]` is bit 0 of x in cake and GCS. While baguette's bits
  are of `x - lo`, giving them that name would make the same string mean two numbers. So option B
  renames the atoms, not the offset bits.
- **Under `--e2e` a shared name is a shared variable.** baguette's proof is checked against cake's
  `.opb`, which already defines `i[X][ge<k>]` wherever one of its constraints asked for it. A `red`
  minting a literal of that name is no longer fresh. `e2e.ml` would have to cite cake's
  `@i[X][ge<k>][f]` / `[r]` when they exist and mint only the others. That is less work in the proof,
  more knowledge in the prefix (which atoms cake writes is a function of the `.scp`, PROOF-FORMAT §3b).

## 4. The options, on the example

### A. Name only the new interval literal

`.opb` unchanged. The interval literal of D-0282 is `x_in_1001_1003`, beside `x_ge_1001` and
`x_eq_1002`. Files: `lit.ml` (one constructor), PROOF-FORMAT §3 (one sentence). Re-recorded: nothing,
since no interval literal is written today.

### B. Every name in the bracket form, bits still offset

```
@c5 +1 ~x_bit_0 +2 ~x_bit_1 +4 ~x_bit_2 +1 ~y_bit_0 +2 ~y_bit_1 >= 5 ;       (unchanged; or i[x][o0] ...)
@B1 red +1 x_bit_0 +2 x_bit_1 +4 x_bit_2 +6 ~i[x][ge1006] >= 6 : i[x][ge1006] -> 0 ;
rup +1 ~i[x][ge1006] +1 ~i[y][ge1002] >= 1 ;
```

The proof's atoms read as GCS's do; the `.opb` is exactly as unreadable as today, because the
offset and the normalisation are untouched. Files: `lit.ml` and `text.ml` (the rendering and its
cached prefixes, D-0209), `encoding.ml` (the name tables), `e2e.ml` (section 3's shared atoms, or a
rename of baguette's atoms in the prefix), the unit tests that pin names (`test_proof`, 17 test files
spell `_ge_`), `scripts/mutate_proof.sh` and `e2e_lane.sh` (their patterns), 36 test models whose
comments quote proof lines, PROOF-FORMAT §3 (the naming section is normative). 29 files under
`lib/` and `bin/` spell `_ge_` or `_bit_`. Re-recorded: every proof hash of the diff lane
(`bench/diff/reference`) and the e2e lane's expected lines.

### C. B, and the bits are the two's complement of x (cake's and GCS's encoding)

```
@c1 +1 i[x][b0] +2 i[x][b1] ... +512 i[x][b9] >= 1000 ;                     x >= 1000, readable
@c2 +1 ~i[x][b0] ... +512 ~i[x][b9] >= 16 ;                                  x <= 1007
@c5 +1 ~i[x][b0] ... +512 ~i[x][b9] +1 ~i[y][b0] ... +512 ~i[y][b9] >= 41 ;  x + y <= 2005
@c6 +1 i[x][b0] ... +512 i[x][b9] >= 1005 ;                                  x >= 1005, readable
@B1 red +1 i[x][b0] ... +512 i[x][b9] +1006 ~i[x][ge1006] >= 1006 : i[x][ge1006] -> 0 ;
```

`>=` rows now carry real values. `<=` rows do not, unless the writer also stops normalising them:
`-1 i[x][b0] ... -512 i[x][b9] -1 i[y][b0] ... >= -2005` is accepted by VeriPB (baguette already
writes `@c2` that way) and reads `x + y <= 2005`. Under the offset the same signed form would read
`>= -5`. What C does to each piece:

| piece | under C |
|---|---|
| number of bits | x in 1000..1007: 10 instead of 3 (`bit_length(1007)` against `bit_length(7)`). Measured below on the Challenge set: +0.9 % in total |
| the shared fold with the order encoding (D-0130) | still works: each term folds its own constant, `lo` for an order term (`x = lo + Σ x_ge_v`), 0 for a two's-complement term. D-0130's argument was uniformity (one fold for both arms), not necessity. The order arm keeps its offset fold, so `@c10` of section 1 stays `>= 5` under C |
| `@lb` / `@ub` | both become real constraints (under the offset `@lb` is always `>= 0`, trivially true); still two rows, still consecutive |
| on-demand atoms | the same `red` pair, its big-M `k = v` (plus `2^h` with a sign bit) instead of `v - lo`; same line count |
| `--e2e`'s bridge | **disappears for bits**: baguette's bits ARE cake's `i[X][b<j>]`, so the adder (a `red` pair per digit and per carry, then the `pol` sums, D-0196) is not written; the bound rows can cite cake's `@i[X][lb]` / `[ub]` |
| `BAGUETTE_ARITH_SPLIT`'s sign Boolean (`arith_aux.ml`, `b <-> x >= 0`) | untouched: it is a model-level Boolean of the builder, not a bit of the encoding. Under C it equals `~i[x][sign]` when `lo < 0`, an identification nobody makes today. The binary split's `y = lo + Σ 2^j t_j` (D-0276) is an offset form too, and could stay one |
| `ladder.ml`'s bits arm, `justify.ml`, `pb_analysis.ml`, `trace.ml` | every place that reads `lo` as the bits' origin: the constants of the `pol` lines change, their shape does not |

Files: B's, plus `encoding.ml` (`declare_int_bits`, `linear_terms_int_lin_le`, `ensure_atom`,
`bound_lines`), `ladder.ml`, `justify.ml`, `pb_analysis.ml`, `e2e.ml` (the T7 bridge removed),
PROOF-FORMAT §3 and §3b. Re-recorded: B's, plus every `.opb` of a model with a bits variable whose
`lo != 0` (95.3 % of variables have `lo = 0`, section 5).

### D. Keep the offset, say it in the file

```
* x = 1000 + sum 2^i x_bit_i, in 1000..1007
* y = 1000 + sum 2^i y_bit_i, in 1000..1003
@c5 +1 ~x_bit_0 +2 ~x_bit_1 +4 ~x_bit_2 +1 ~y_bit_0 +2 ~y_bit_1 >= 5 ;
```

A comment line per variable (and, if wanted, one per model row naming its FlatZinc constraint, as
the `* baguette:` header line already does for the file). VeriPB ignores `*` lines (measured below:
time +4 %, RSS unchanged). Files: `opb.ml` only, behind `--proof-comments` (which today changes only
the `.pbp`) or always. Re-recorded: nothing if behind the flag; the `.opb` bytes if always (the `.pbp`
and its hashes do not move, since the line count of constraints is unchanged).

## 5. Measurements

### 5.1 Offset against two's complement on the checker (`gen_names.py`, `results-2026-11-30.tsv`)

x, y over `[lo, lo+w-1]`, a row `x + y <= c`, a reified bound `zz <-> x >= m` (two big-M rows), and
per case: a propagation (two atoms minted, one `pol` of 3 citations, one `ia`), the reified bound
used by one `rup`, an UNSAT by one `pol`, and each with a mutation. 240 runs: every `ok` verified,
every mutation refused, in both encodings, at every `lo` and `w`. Checker time 0.00 s and RSS 11 MB
everywhere: at this size the difference is only in bits.

| lo | w = 16: bits per variable, off / tc | `.opb` B | w = 2^20: bits, off / tc | `.opb` B |
|---|---|---|---|---|
| 0 | 4 / 4 | 465 / 497 | 20 / 20 | 2 442 / 2 602 |
| 1 000 | 4 / 10 | 465 / 1 190 | 20 / 21 | 2 442 / 2 780 |
| 10^9 | 4 / 30 | 465 / 4 291 | 20 / 30 | 2 442 / 4 291 |
| −w/2 (straddles 0) | 4 / 4 (3 + sign) | 465 / 511 | 20 / 20 | 2 442 / 2 608 |
| −10^9 | 4 / 31 | 465 / 4 479 | 20 / 31 | 2 442 / 4 479 |

A `pol` cites the same 3 lines in both; each cited row has as many terms as the variable has bits,
so the work of one propagation scales with the bits column: ×7.5 at `lo = 10^9, w = 16`, ×1 at
`lo = 0`. The `.pbp` of the propagation: 546 / 610 bytes at `lo = 0, w = 16`, 682 / 2 748 at `lo = −10^9`.

### 5.2 What a comment line costs the checker

10^5 and 10^6 variables of width 16, each with its two bound rows, with and without a 54-byte
comment line each:

| variables | `.opb` without / with | veripb s | RSS |
|---|---|---|---|
| 10^5 | 14.5 / 19.9 MB | 0.20 / 0.21 | 161 / 161 MB |
| 10^6 | 153 / 209 MB | 2.60 / 2.71 | 1 609 / 1 609 MB |

### 5.3 The Challenge set (series-20261128, 1 575 flattened instances, `scan_lo.py` run on fataepyc-07)

| | variables | share |
|---|---|---|
| integer declarations | 29 715 667 | |
| `lo = 0` | 28 332 286 | 95.3 % |
| `lo > 0` | 1 215 194 | 4.1 % |
| `lo < 0` | 168 187 | 0.57 % (496 instances have at least one) |
| width ≥ 2 (eligible for bits by width) | 5 710 780 | |
| their bits, offset → two's complement | 46 120 740 → 46 526 247 | **+0.88 %** |
| variables paying 5 or more extra bits | 1 876 | |

Per instance, the ratio of two's-complement to offset bits: median 1.000, 90th percentile 1.067,
99th 1.25, maximum 1.50. The largest absolute cost is table-layout p2000 (+209 k bits on 4.24 M).
Caveat: the count is over declarations of width ≥ 2, not over the variables `held_families` lets onto
bits; the held ones would not pay either way.

## 6. What this says

- The cost of C in bits is negligible on the Challenge set (+0.9 %); its benefit is a `.opb` whose
  bits and atoms mean what cake's and GCS's mean, `>=` rows with real constants, and no adder in the
  `--e2e` prefix. Its cost is a change of the normative encoding and every artefact.
- B without C makes the proof's atoms look like GCS's and leaves the `.opb`, which is what the user
  read, as it is.
- D fixes the reading for the price of `opb.ml` and nothing re-recorded, and does not bring
  baguette closer to GCS or cake.
- The normalised `<=` rows are unreadable under every option; writing them with signed
  coefficients is a separate, cheap lever (and under the offset it still shows offset constants).

The D-0282 corrections and the recommendation are in D-0289 (DECISIONS.md).
